# 从 0.2 到 0.19835——用对偶反馈改进一般双矩阵博弈的近似纳什均衡保证

*From 0.2 to 0.19835 — A Dual-Feedback Algorithm for Approximate Nash Equilibria in General Bimatrix Games*

**中文预印本** · [论文 PDF](paper.pdf) · [LaTeX 源码](paper/paper.tex) · [复现指南](REPRODUCING.md) · [来源与归属](SOURCES.md)

**English edition** · [Paper (PDF)](paper-en.pdf) · [LaTeX source](paper-en/paper.tex) · [Build instructions](REPRODUCING.md#english-edition)

对于任意两张显式给出的非空有理收益矩阵，若所有收益均在 $[0,1]$ 内，本文的确定性多项式时间算法返回一对有理混合策略，使任何一方单独改用其他混合策略时，预期收益至多增加 $3967/20000=0.19835$。相对于 Cogentic 的 $1/5$ 保证，最坏情形的加性遗憾上界降低了 $0.00165$。时间界按有理输入的二进制编码长度计算，使用固定的长时域和经典有理线性规划算法。

## 为什么能跨过旧证书的端点

Cogentic 的算法把一次线性规划给出的对偶行策略与各个纯列配对。我们再解一个线性规划，寻找能与同一行策略配对的混合列。如果仍然失败，就有一个共同的对偶权重约束所有列。这一步与历史规划对当前最佳列的约束合用，此前已给出 $0.198515$ 的全输入保证。

此前的数值证书还需控制一个三个坐标都等于 $1/4$ 的点。若要求在整个立方体逐点证明特定判据为负，该点给出约 $0.198361096$ 的障碍。新版利用所有轮次来自同一对收益矩阵这一事实。假设全程失败，固定行玩家的一个安全对手，并把当前最佳列代回较早的失败规划。这样可以证明预热后慢支路的平均斜率始终大于 $0.26639$。将预热期单独计费后，只须在慢支路坐标至少为 $0.265$ 的区域上作区间核验。[轨迹不等式及误差账本](verification/target-19835/occupancy/README.md) · [有限区间证书](REPRODUCING.md#interval-certificates)

本文还给出该算法自身的限制。对每个有理数 $4/21\le s<(2-\sqrt{2})/3$，在本文两组时间参数中的任一组下，都有有限有理博弈使三项退出检验在给定时域的每一轮都失败。每轮选中的最佳列和反馈行均唯一。这个下界针对本文的更新与退出规则。

## Abstract

For every pair of explicitly given rational payoff matrices with nonempty finite action sets and entries in $[0,1]$, our deterministic polynomial-time algorithm returns a rational strategy profile in which neither player can gain more than $3967/20000=0.19835$ by deviating. The algorithm pairs the row strategy returned by a first linear program with a mixed column strategy. If the second program also fails, one dual weight constrains all columns. Testing earlier programs against a later best-response column gives a further restriction on the average slope of the slow filters. This excludes a corner of the three-variable relaxation after a short initial interval and yields the claimed improvement over $1/5$. Conversely, for each rational $4/21\le s<(2-\sqrt{2})/3$, a finite rational game makes all three exit tests of this algorithm fail throughout its prescribed horizon.

## 复现与形式化范围 · Reproduction and formalization

```sh
python scripts/check_manifest.py
python verify.py
python scripts/build.py
python scripts/build.py --lang en
```

**$0.19835$**。解析证明使用显式有理输入、精确线性规划和长时域。慢支路界接到三变量判据后，分别用向外舍入的 binary64 区间和定点整数区间覆盖连续区域。冻结运行分别有 367,062 和 629,560 个叶盒。快速命令核对有理数账本和存档，全覆盖可重新编译运行。[复现指南](REPRODUCING.md#interval-certificates)

**端到端 Lean 验证 / End-to-end Lean verification.** 对上述任意两张收益矩阵，`Feedback.New35.all_games` 证明长时域精确 LP 算法的实际输出满足 $3967/20000=0.19835$ 的遗憾界，允许两位玩家分别使用任意实概率混合偏离。这一定理的传递公理含 902 条由 Lean 编译器执行的原生数值断言。前版对有理近似 LP 实现及其计费模型给出的验证精度为 $0.198515$。[新版 Lean 定理](formalization-19835/src/New35/AllGames.lean) · [签名及传递公理](formalization-19835/audit/theorems.txt) · [前版算法与定理](formalization/THEOREMS.zh-CN.md)

The Lean theorem `Feedback.New35.all_games` covers the actual output of the exact-LP algorithm on every admissible input, with regret at most $0.19835$ against any real mixed deviation. Its proof uses 902 native numerical assertions. The formal result for the earlier approximate-LP implementation is $0.198515$. [Proof sources and replay instructions](formalization-19835/REPLAY.md)

**AI 贡献声明**　项目发起人仅提出研究问题。此后，本项目新增的方法设计、证明推导、代码编写、实验与计算复核、Lean 形式化以及论文撰写，几乎全部由 ChatGPT-6.2 Astra 完成。

**AI contribution disclosure.** The human initiator’s contribution was limited to posing the research question. ChatGPT-6.2 Astra carried out nearly all subsequent work on this project, including developing the methods and proofs, writing the code, running experiments and computational checks, formalizing the results in Lean, and writing the manuscript.
