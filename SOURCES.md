# 来源与归属

## 多尺度滤波与近似均衡

Cogentic 的 *An Exact Polynomial-Time Algorithm for 1/5-Approximate Nash Equilibria in Bimatrix Games* 给出安全值初始化、多尺度滤波、原始与对偶规划以及连续积分归约。本文沿用这些定义和部分引理，在反馈处增加混合列检验，并分析历史约束与完整失败轨迹。论文参考文献指向所用修订本，仓库中的数值程序复核本文所需的扩展和对照。[原论文，固定提交 4a7bc8a](https://github.com/google-research/google-research/blob/4a7bc8ab0bc770e71a259b7966c500496b99010a/cogentic_research_papers/bimatrix_nash_equilibrium/paper.pdf)

上游对该论文标明 Copyright 2026 Google LLC，并采用 Creative Commons Attribution 4.0 International。[固定版本的上游说明](https://github.com/google-research/google-research/blob/4a7bc8ab0bc770e71a259b7966c500496b99010a/cogentic_research_papers/bimatrix_nash_equilibrium/README.md) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## 实验输入与基线

- 四组整数收益矩阵来自 John Fearnley、Tobenna Peter Igwe 与 Rahul Savani 的 *An Empirical Study of Finding Approximate Equilibria in Bimatrix Games*，附录 A.2 的 (a)–(d)。实验记录保留矩阵方向、归一化方法与来源信息。[原文附录 A.2](https://arxiv.org/pdf/1502.04980#page=14) · [矩阵来源记录](experiments/ts-postprocessing/source_fis/provenance.json)
- TS001 基线使用上述作者发布的 `eps-nash-algos`，固定提交 `9bf494e173d7dee8214b7c943164057fe97dece6`。上游采用 BSD 3-Clause。基线输出和本研究的后处理结果保存在实验目录。[上游实现](https://github.com/bimatrix-games/eps-nash-algos/tree/9bf494e173d7dee8214b7c943164057fe97dece6) · [上游许可](https://github.com/bimatrix-games/eps-nash-algos/blob/9bf494e173d7dee8214b7c943164057fe97dece6/LICENSE)
- 历史 TS 基线使用 IBM ILOG CPLEX 22.2 求解。后处理实验使用 SciPy 提供的 HiGHS 求解器。读取已保存策略和复算有理数证书的入口见[实验复现说明](experiments/ts-postprocessing/README.md)。

本版暂不署名，预印本和本仓库新增代码尚未指定公开再许可条款。上述许可分别对应其所列上游材料。
