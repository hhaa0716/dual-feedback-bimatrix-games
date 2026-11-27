# 有理矩阵博弈的定精度整数求解器

本补充工程给出 03A 备选实现所用的矩阵博弈子程序。它在同一次确定性执行中输出一对策略、一个下界和一个上界，并按实际操作数的二进制位长为整数运算计费。

## 总定理

入口为 `Feedback.ApproximateOracleContract.fixed_precision`。先给定正整数 $N$，存在一个非负整数系数多项式 $Q_N$，使得以下结论对所有满足条件的矩阵同时成立。取非空的 $m\times n$ 有理矩阵 $A$，所有条目位于 $[-1,1]$。参数 $L$ 满足 $m,n\le L$，并且每一条目在规范表示下的分子绝对值与正分母均不超过 $2^L$。

运行 `Feedback.ApproximateEncodedOracle.solve A N` 一次，以 $x,y$ 表示返回的两个概率向量，以 $l,u$ 表示两个有理端点。所有输出分母均为正，且

$$
\max_i(Ay)_i\le u,\qquad l\le\min_j(x^\mathsf{T}A)_j,\qquad
u-l\le 1/N.
$$

这次执行的整数指令费用之和至多为 $Q_N(L)$。多项式先于矩阵与维数选定。取 $N=2^{49}$ 可供 03A 内部精度的证明调用，具体算例另取 $N=1$ 以便直接运行。

## 执行与费用

1. 将每个有理收益按 $K=6N$ 缩放取整，保存完整整数表。运行 $T=mK^2$ 轮，每轮从上轮缓存的分数、累计行权、列计数和共同分母开始，选出整数加权和最小的列，平局时取最小列编号。
2. 以最终整数缓存给出两份策略的共同分母表示。在原有理收益表上分别计算两侧的全部纯偏离收益，以正分母交叉相乘选出极值，将最后的共同缩放并入所选分母。输出保留未约分的整数对。
3. `ApproximatePrimitives.cost` 以两操作数较大的有符号位宽为基准，加减、比较、取较大值按一次位宽，乘法及有向整除按位宽的平方。主定理界定这个原语模型中的实际费用。`ticks` 的统计、数据结构管理及主机运行时间属于不同的计量层。端点表的构造及规范化、求解器外层的分支和滤波时钟属于整机费用。

`solve_correct` 与 `certificate_eq_cached` 将返回的两个完整策略及两个端点对接到正文备选实现采用的 `ApproximateCache.solveCached`。`solve_ticks` 统计同一个 `solve` 的预处理、缓存循环、原表读出、极值选择及分母缩放。`strategy_width_polynomial` 和 `payoff_width_polynomial` 界定同一输出的整数表示。`ApproximateOraclePolynomial.solve_ticks_le_witness` 给出显式多项式见证。上述简写的 `solve_`、`certificate_` 和位宽定理位于 `Feedback.ApproximateEncodedOracle` 命名空间。

## 本地复核

本目录与主工程 `formalization` 并列。工具链固定为 Lean 4.33.1，mathlib 固定为 `0df444a360eaa60ab8c11dca51a86af692955474`。依赖版本及相对路径记录在 `lake-manifest.json`。准备好锁定的依赖后，在本目录执行

```sh
lake build
lake env lean -DwarningAsError=true CheckAxioms.lean
lake env lean -DwarningAsError=true Smoke.lean
lake env leanchecker -v OracleCost Feedback.ApproximateLP Feedback.ApproximateCache Feedback.ApproximateCachedSolve Feedback.ApproximateDigitCost Feedback.ApproximateMeter Feedback.ApproximateMeterBasic Feedback.ApproximateMeterSum Feedback.ApproximateMinCost Feedback.ApproximatePrimitives Feedback.ApproximateRoundMeter
```

`CheckAxioms.lean` 检查本闭包内的公开定理，并按定义模块检查新增公理。允许的传递公理为 `propext`、`Classical.choice` 和 `Quot.sound`。`Smoke.lean` 在 $A=(-1/2,1/2)$ 和 $N=1$ 上运行真实编码求解器，检查 $x=(1), y=(1,0), l=u=-1/2$ 以及实际计费落在已证界内。

本包从主工程引用 10 个逐文件哈希相同的模块，提供其余 17 个证明模块与一个汇总入口。新增物理模块以前缀 `OracleCost.` 导入，定理的 Lean 命名空间仍为 `Feedback.`。`module-map.json` 列出全部 27 个证明模块的来源、归属和哈希。

发布版已在两个项目的全新构建目录中从源码严格编译以上 28 个模块。公理审计覆盖 1,061 条本地声明记录与 325 个公开定理。算例返回 4,564 个费用单位。单独的 `leanchecker` 命令列作可复核步骤，本版保存的完成记录见 `verification/summary.json`。

