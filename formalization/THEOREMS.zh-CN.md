# 前版 $0.198515$ 的输入、返回值与证明入口

这里的“定理 1”指 $0.198515$ 版的全输入定理。下面列出的精确 LP、近似 LP 和带费用计数器的整数算法均保留该精度。现稿定理 1 在精确有理 LP 模型下给出 $0.19835$ 的全输入保证。[现稿 Lean 定理](../formalization-19835/src/New35/AllGames.lean)

**先读一个定理即可核对输出保证。** `Feedback.MainTheorem.solve_mixed_deviations` 的结论直接写出了求解器返回值、两组概率的非负性与归一化，以及在原始收益矩阵上的两个期望收益差。它允许对手一方保持原策略时，另一方改用任意实概率混合策略。所有收益差都用有限求和表示。要检查证明，请在构建过的 `optional-native` 目录执行 `lake env lean -DwarningAsError=true MainTheorem.lean`。[完整定理](../optional-native/MainTheorem.lean)

对带费用计数器的整数实现，`Feedback.NativeGame.integer_game_guarantee` 同时约束一次运行的返回策略和所耗整数原语费用。令 $L$ 为两张显式有理表的编码位长，定理给出的多项式 $P$ 与矩阵规模无关。输入位流的解析和宿主内存管理在这一计量模型之外。[全输入费用与正确性定理](../host-native-joint/HostNativeJoint.lean) · [结论定义](../host-cost/HostCost/HostJointTheorem.lean) · [相邻工程的编译及传递公理](../host-native-joint/verification/canonical.json)



给定正整数 $m,n$ 和两张矩阵 $R,C\in([0,1]\cap\mathbb Q)^{m\times n}$。对算法返回的有理混合策略 $x\in\Delta_m, y\in\Delta_n$，所证的两个不等式为

$$
\max_i (e_i-x)^\top R y\le s,\qquad
\max_j x^\top C(e_j-y)\le s,\qquad
s=39703/200000=0.198515 .
$$

| 全输入定理 | 定理类型中的输出 |
| --- | --- |
| `Feedback.NativeGame.game_guarantee` | `PaperAlgorithm.Certified` 断言精确规划算法 `paperOutput` 返回 `some`，见证是上述有理策略对，其实数表示等于实际输出。[总定理](../optional-native/NativeForest/GameGuarantee.lean) · [Certified 定义](Feedback/PaperAlgorithm.lean) |
| `Feedback.NativeGame.approximate_game_guarantee` | 定理直接给出 $x,y$，断言可执行算法 `ApproximateRun.solve` 返回 `some (x,y)`，并给出近似均衡条件及双方遗憾界。[总定理](../optional-native/NativeForest/ApproximateGameGuarantee.lean) · [求解规则](Feedback/ApproximateRun.lean) |

两项定理均无立方体界、成功轮次或外部 LP 输出等前提。它们用同一个 `Feedback.Cube.NativeForest.full_cube` 实例化各自的解析归约。该数值定理在 $[1/4,4]^3$ 的每一点上证明真实目标函数值至多为 $-10^{-6}$。原生求值的 131 条子树断言与三个标准公理组成其传递公理依赖。[数值总定理](../optional-native/NativeForest/Full.lean) · [公理审计](../optional-native/NativeAxioms.lean) · [数值说明](NUMERICS.zh-CN.md)

## 从一次运行到全域不等式

1. **初始化与退出。** 两方安全值都低时直接返回。需要从列方开始时，先交换玩家，再把输出换回原游戏。过滤阶段依次检验首次 LP 的原始输出、该 LP 的对偶行策略与各纯列的配对、同一对偶行策略与参考 LP 所选混合列的配对。首次通过后向相应的纯最佳回应混合，得到满足上述两项界的策略。[PaperAlgorithm.lean](Feedback/PaperAlgorithm.lean) · [RationalRun.lean](Feedback/RationalRun.lean) · [AlgorithmExit.lean](Feedback/AlgorithmExit.lean)
2. **同一次失败运行。** 每轮的逐列分离式允许把后来的最佳列代回此前各轮。在其实际对偶行策略上求第二个 LP 后，这份参考解的同一权重约束该轮的所有列。选取未来各时刻的不同列时，证明保留源时刻的权重，对真实舍入更新产生的轨迹积分。[Prefix.lean](Feedback/Prefix.lean) · [ActualReference.lean](Feedback/ActualReference.lean) · [PhysicalSharedObservation.lean](Feedback/PhysicalSharedObservation.lean)
3. **关闭解析前提。** 从假想的全程失败轨迹推出时间均值下界，经滤波核比较、共同权重和势函数修正，得到对应的逐点上界。每个时刻的三个坐标都落在闭立方体内。将数值上界代入，连同有限时域误差的严格余量得到矛盾。`Feedback.PhysicalConclusion.game_guarantee_of_cube` 因此只需输入矩阵满足通常条件及 `UniversalBound` 成立，就能得出精确算法的返回保证。[失败轨迹的均值](Feedback/FailedRunMean.lean) · [逐时修正](Feedback/CorrectedRunPoint.lean) · [误差合计](Feedback/LongLedger.lean) · [全输入归约](Feedback/PhysicalConclusion.lean)
4. **近似 LP 实现。** 取内部目标 $p=s-2^{-48}$，各 LP 的原始与对偶界相差至多 $2^{-49}$，退出时依外部目标 $s$ 修正。证明把近似算法的失败轨迹接到同一个立方体界。`Feedback.ApproximateRun.all_games_of_cube` 把全域界列为显式前提，原生总定理用同一数值证书消去这个前提。[参数比较](Feedback/SlackParameters.lean) · [失败轨迹的归约](Feedback/RobustExclusion.lean) · [条件定理](Feedback/ApproximateCube.lean)

## 时间与实现

精确算法中，Lean 用经典选择固定有理最优原始解和对偶解。论文所述实现可调用确定性的精确有理 LP 算法，在最优面上固定一个基本解。子式给出坐标位长界，每次舍入又重置网格分母。将经典 LP 的多项式位时间界与这些估计合并，得到定理 1 的位复杂度论证。上述两个 Lean 总定理的结论均为求解正确性，通用精确 LP 后端的位操作数使用这一经典结果。[RationalStage.lean](Feedback/RationalStage.lean) · [论文](../paper.pdf)

长时域取 $K=3\cdot2^{72}$ 条滤波支路，$S=2^{36}64^{K-1}$，$\mu=2^{-30}$，$T=\lceil40S/\mu\rceil+1$。这些常数独立于输入位长。近似 LP 子程序对 $d$ 行、容差 $1/N$ 执行 $d(6N)^2$ 步，论文精度取 $N=2^{49}$。机器证明对任意输入和时刻推理。数值证书只须对固定的三变量区域作一次全域计算。附录 J 的毫秒数测量的是给定 TS 策略后的一轮后处理。[时域定义](Feedback/Clocks.lean) · [整数近似规划](Feedback/ApproximateLP.lean) · [实验说明](../experiments/ts-postprocessing/README.md)

现稿定理 2 研究指定更新规则在反例族上的整段失败，第 6 节给出一般构造，附录 D 给出归纳证明。可在缩小的实例上独立重算逐轮的严格不等式。[第 6 节](../paper/cross-round/barrier-main.tex) · [附录 D](../paper/cross-round/barrier.tex) · [复现指南](../REPRODUCING.md)
